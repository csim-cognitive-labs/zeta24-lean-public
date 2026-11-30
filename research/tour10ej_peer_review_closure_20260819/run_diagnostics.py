#!/usr/bin/env python3
"""Deterministic diagnostics for the exact adjacent prime-state coefficients.

No numerical result emitted here is used by Lean.  The implementation mirrors
`grammarPrimeStateChi3 (n+2) * grammarPrimeStateChi3 (n+3)` and
`grammarCrossV2` exactly on primes of index at least two.
"""

from __future__ import annotations

import argparse
import json
import math


def prime_upper_bound(count: int) -> int:
    if count < 6:
        return 15
    x = float(count)
    return math.ceil(x * (math.log(x) + math.log(math.log(x)))) + 16


def first_primes(count: int) -> list[int]:
    limit = prime_upper_bound(count)
    while True:
        sieve = bytearray(b"\x01") * (limit + 1)
        sieve[0:2] = b"\x00\x00"
        for q in range(2, math.isqrt(limit) + 1):
            if sieve[q]:
                start = q * q
                sieve[start : limit + 1 : q] = b"\x00" * (((limit - start) // q) + 1)
        primes = [i for i, flag in enumerate(sieve) if flag]
        if len(primes) >= count:
            return primes[:count]
        limit *= 2


def state(prime: int) -> int:
    residue = prime % 6
    if residue == 1:
        return 1
    if residue == 5:
        return -1
    raise ValueError(f"unexpected prime residue after index 1: {prime} mod 6 = {residue}")


def slope(points: list[tuple[int, int]]) -> float | None:
    usable = [(math.log(k), math.log(abs(a))) for k, a in points if k > 1 and a != 0]
    if len(usable) < 2:
        return None
    xbar = sum(x for x, _ in usable) / len(usable)
    ybar = sum(y for _, y in usable) / len(usable)
    denom = sum((x - xbar) ** 2 for x, _ in usable)
    if denom == 0:
        return None
    return sum((x - xbar) * (y - ybar) for x, y in usable) / denom


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--n", type=int, default=1_000_000)
    args = parser.parse_args()
    nmax = args.n
    if nmax < 16:
        raise SystemExit("--n must be at least 16")

    primes = first_primes(nmax + 3)
    states = [state(primes[i]) for i in range(2, nmax + 3)]
    coeff = [states[i] * states[i + 1] for i in range(nmax)]
    cross = [int(states[i] != states[i + 1]) for i in range(nmax)]

    prefix_a = [0]
    prefix_c = [0]
    max_abs = 0
    for a, c in zip(coeff, cross):
        prefix_a.append(prefix_a[-1] + a)
        prefix_c.append(prefix_c[-1] + c)
        max_abs = max(max_abs, abs(prefix_a[-1]))

    checkpoints = sorted({nmax, *(max(1, nmax * j // 8) for j in range(1, 8))})
    prefix_rows = []
    for k in checkpoints:
        a = prefix_a[k]
        root = math.sqrt(k)
        loglog = math.log(math.log(k)) if k > math.e else None
        prefix_rows.append(
            {
                "N": k,
                "A": a,
                "C": prefix_c[k],
                "abs_A_over_sqrt_N": abs(a) / root,
                "abs_A_over_sqrt_N_loglog_N": (
                    abs(a) / math.sqrt(k * loglog) if loglog and loglog > 0 else None
                ),
                "change_frequency": prefix_c[k] / k,
            }
        )

    windows = []
    for j in range(4):
        lo = nmax * j // 4
        hi = nmax * (j + 1) // 4
        counts = {"tau11": 0, "tau15": 0, "tau51": 0, "tau55": 0}
        sample = []
        stride = max(1, (hi - lo) // 128)
        for i in range(lo, hi):
            pair = (states[i], states[i + 1])
            name = {(+1, +1): "tau11", (+1, -1): "tau15",
                    (-1, +1): "tau51", (-1, -1): "tau55"}[pair]
            counts[name] += 1
            if (i - lo + 1) % stride == 0:
                sample.append((i - lo + 1, prefix_a[i + 1] - prefix_a[lo]))
        length = hi - lo
        block_a = prefix_a[hi] - prefix_a[lo]
        windows.append(
            {
                "range": [lo, hi],
                "length": length,
                "A_block": block_a,
                "C_block": prefix_c[hi] - prefix_c[lo],
                "abs_A_block_over_sqrt_length": abs(block_a) / math.sqrt(length),
                "transition_counts": counts,
                "change_frequency": (prefix_c[hi] - prefix_c[lo]) / length,
                "loglog_slope_abs_block_prefix": slope(sample),
            }
        )

    total_counts = {key: sum(w["transition_counts"][key] for w in windows)
                    for key in ("tau11", "tau15", "tau51", "tau55")}
    result = {
        "deterministic": True,
        "seed": None,
        "dependencies": ["Python standard library"],
        "N": nmax,
        "last_prime_used": primes[nmax + 2],
        "definitions": {
            "state": "+1 for p mod 6 = 1; -1 for p mod 6 = 5",
            "A(N)": "sum_{n<N} state(p[n+2])*state(p[n+3])",
            "C(N)": "count_{n<N}(state(p[n+2]) != state(p[n+3]))",
            "exact_identity": "A(N) = N - 2*C(N)",
        },
        "A_N": prefix_a[nmax],
        "C_N": prefix_c[nmax],
        "identity_check": prefix_a[nmax] == nmax - 2 * prefix_c[nmax],
        "max_abs_A_prefix": max_abs,
        "abs_A_N_over_sqrt_N": abs(prefix_a[nmax]) / math.sqrt(nmax),
        "abs_A_N_over_sqrt_N_loglog_N": abs(prefix_a[nmax])
        / math.sqrt(nmax * math.log(math.log(nmax))),
        "transition_counts": total_counts,
        "change_frequency": prefix_c[nmax] / nmax,
        "prefix_checkpoints": prefix_rows,
        "disjoint_windows": windows,
        "interpretation_guard": "finite diagnostics only; not a proof premise or asymptotic law",
    }
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
