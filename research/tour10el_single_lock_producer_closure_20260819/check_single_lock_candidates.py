#!/usr/bin/env python3
"""Deterministic numerical falsification checks for Tour 10EL; never a proof premise."""

import math
import mpmath as mp

mp.mp.dps = 70

PRIMES = [2, 3, 5, 7, 11, 13, 17, 19]


def tower_character(base, rho):
    return mp.power(base, -(rho - mp.mpf("0.5")))


def regular_value(rho):
    return -mp.diff(mp.zeta, rho, 2) / (2 * mp.diff(mp.zeta, rho, 1))


def regular_jet(rho):
    z1, z2, z3 = (mp.diff(mp.zeta, rho, k) for k in (1, 2, 3))
    return -z3 / (3 * z1) + z2**2 / (4 * z1**2)


def base_ratio_residual(rho, datum, m, n):
    a_m = 1 / tower_character(PRIMES[m], rho)
    a_n = 1 / tower_character(PRIMES[n], rho)
    datum_ratio = (a_m * datum) / (a_n * datum)
    holonomy = tower_character(PRIMES[n], rho) / tower_character(PRIMES[m], rho)
    return abs(datum_ratio - holonomy)


def cell_residuals(rho, n):
    ratio = mp.mpf(PRIMES[n + 2]) / PRIMES[n]
    defect = mp.re(rho) - mp.mpf("0.5")
    left = mp.power(ratio, -defect)
    right = mp.power(ratio, defect)
    return abs(left * right - 1), abs(left - right)


def sieve(limit):
    flags = bytearray(b"\x01") * (limit + 1)
    flags[:2] = b"\x00\x00"
    for p in range(2, math.isqrt(limit) + 1):
        if flags[p]:
            flags[p * p : limit + 1 : p] = b"\x00" * (((limit - p * p) // p) + 1)
    return [n for n, flag in enumerate(flags) if flag]


def adjacent_sum_check():
    primes = sieve(1_500_000)
    signs = [1 if p % 6 == 1 else -1 for p in primes[2:]]
    checkpoints = {100, 1_000, 10_000, 100_000}
    total = 0
    for n in range(max(checkpoints)):
        total += signs[n] * signs[n + 1]
        size = n + 1
        if size in checkpoints:
            print(
                "H5",
                "N",
                size,
                "abs-sum",
                abs(total),
                "ratio",
                f"{abs(total) / size:.8f}",
            )


zeros = [mp.zetazero(index) for index in (1, 2, 3)]
generic = [
    mp.mpc("0.37", mp.im(zeros[0])),
    mp.mpc("0.63", mp.im(zeros[0])),
    mp.mpc("0.29", mp.im(zeros[1])),
]

for label, points in (("zero", zeros), ("generic", generic)):
    for index, rho in enumerate(points, 1):
        value = regular_value(rho) if label == "zero" else -mp.diff(mp.zeta, rho) / mp.zeta(rho)
        jet = regular_jet(rho) if label == "zero" else mp.diff(
            lambda s: -mp.diff(mp.zeta, s) / mp.zeta(s), rho
        )
        for m, n in ((2, 4), (3, 5)):
            print(
                "H1H2",
                label,
                index,
                "bases",
                f"{m},{n}",
                "value-residual",
                mp.nstr(base_ratio_residual(rho, value, m, n), 8),
                "jet-residual",
                mp.nstr(base_ratio_residual(rho, jet, m, n), 8),
            )
        for cell in (0, 1, 2, 3, 4):
            product_residual, equality_residual = cell_residuals(rho, cell)
            print(
                "H4",
                label,
                index,
                "cell",
                cell,
                "product-residual",
                mp.nstr(product_residual, 8),
                "equality-residual",
                mp.nstr(equality_residual, 8),
            )

adjacent_sum_check()
