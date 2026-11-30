#!/usr/bin/env python3
from __future__ import annotations

import argparse
import cmath
import csv
import json
import math
from pathlib import Path


def first_n_primes(n: int) -> list[int]:
    if n <= 0:
        return []
    limit = 20 if n < 6 else int(n * (math.log(n) + math.log(math.log(n))) + 100)
    while True:
        sieve = bytearray(b"\x01") * (limit + 1)
        sieve[:2] = b"\x00\x00"
        for p in range(2, int(math.isqrt(limit)) + 1):
            if sieve[p]:
                start = p * p
                sieve[start : limit + 1 : p] = b"\x00" * (((limit - start) // p) + 1)
        primes = [i for i in range(2, limit + 1) if sieve[i]]
        if len(primes) >= n:
            return primes[:n]
        limit *= 2


def state_weight(p: int) -> int:
    return 1 if p % 6 == 5 else 0


def grammar_weight(p0: int, p1: int) -> int:
    return state_weight(p1) - state_weight(p0)


def reflected(rho: complex) -> complex:
    return 1.0 - rho.conjugate()


def row_coeff(rho: complex) -> complex:
    return -1.0 / (rho * (rho + 1.0))


def cpow_real(x: int, rho: complex) -> complex:
    return cmath.exp(rho * math.log(x))


def reflected_difference(x: int, beta: float, gamma: float) -> complex:
    rho = complex(beta, gamma)
    sigma = reflected(rho)
    return row_coeff(rho) * cpow_real(x, rho) - row_coeff(sigma) * cpow_real(x, sigma)


def run(nprimes: int, checkpoints: list[int], cases: list[tuple[float, float]]) -> tuple[list[dict], list[dict]]:
    primes = first_n_primes(nprimes)
    rows: list[dict] = []
    summaries: list[dict] = []

    for beta, gamma in cases:
        covariation = 0j
        cp_index = 0
        case_rows: list[dict] = []

        for i in range(2, nprimes - 1):
            delta = (
                reflected_difference(primes[i + 1], beta, gamma)
                - reflected_difference(primes[i], beta, gamma)
            )
            covariation += grammar_weight(primes[i], primes[i + 1]) * delta
            prime_count = i + 2

            if cp_index < len(checkpoints) and prime_count >= checkpoints[cp_index]:
                x = primes[i + 1]
                exponent = max(beta, 1.0 - beta)
                abs_cov = abs(covariation)
                row = {
                    "beta": beta,
                    "gamma": gamma,
                    "prime_count": checkpoints[cp_index],
                    "X": x,
                    "abs_covariation": abs_cov,
                    "covariation_over_sqrtX": abs_cov / math.sqrt(x),
                    "covariation_over_X_dominant": abs_cov / (x**exponent),
                }
                rows.append(row)
                case_rows.append(row)
                cp_index += 1
                if cp_index == len(checkpoints):
                    break

        tail_slopes: list[float] = []
        for a, b in zip(case_rows[-3:-1], case_rows[-2:]):
            av = float(a["abs_covariation"])
            bv = float(b["abs_covariation"])
            if av > 0 and bv > 0:
                tail_slopes.append(math.log(bv / av) / math.log(float(b["X"]) / float(a["X"])))

        last = case_rows[-1]
        summaries.append(
            {
                "beta": beta,
                "gamma": gamma,
                "last_X": last["X"],
                "last_abs_covariation": last["abs_covariation"],
                "last_covariation_over_sqrtX": last["covariation_over_sqrtX"],
                "last_covariation_over_X_dominant": last["covariation_over_X_dominant"],
                "tail_loglog_slopes": tail_slopes,
                "critical_control": beta == 0.5,
            }
        )

    return rows, summaries


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--nprimes", type=int, default=1_000_000)
    parser.add_argument("--output-dir", type=Path, default=Path(__file__).resolve().parent)
    args = parser.parse_args()

    checkpoints = [10_000, 50_000, 100_000, 200_000, 500_000, 1_000_000]
    checkpoints = [x for x in checkpoints if x <= args.nprimes]
    gamma0 = 14.134725141734693
    cases = [
        (0.50, gamma0),
        (0.51, gamma0),
        (0.60, gamma0),
        (0.75, gamma0),
        (0.90, gamma0),
        (0.60, 1.0),
        (0.60, 100.0),
    ]

    rows, summaries = run(args.nprimes, checkpoints, cases)
    args.output_dir.mkdir(parents=True, exist_ok=True)

    with (args.output_dir / "RESULTS.csv").open("w", newline="", encoding="utf-8") as f:
        writer = csv.DictWriter(f, fieldnames=list(rows[0].keys()))
        writer.writeheader()
        writer.writerows(rows)

    with (args.output_dir / "SUMMARY.json").open("w", encoding="utf-8") as f:
        json.dump(
            {
                "nprimes": args.nprimes,
                "last_prime": first_n_primes(args.nprimes)[-1],
                "checkpoints": checkpoints,
                "summaries": summaries,
                "proof_claim": False,
            },
            f,
            indent=2,
        )


if __name__ == "__main__":
    main()
