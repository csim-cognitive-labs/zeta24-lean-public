#!/usr/bin/env python3
"""Numerical controls for the transformed zero grammar.

PROOF_PREMISE = False. These experiments select Lean targets; they prove nothing.
No network access and no external packages are required.
"""
from __future__ import annotations

import cmath
import math

PROOF_PREMISE = False
GAMMA = 14.134725
LIMIT = 200_000


def primes_upto(n: int) -> list[int]:
    sieve = bytearray(b"\x01") * (n + 1)
    sieve[:2] = b"\x00\x00"
    for p in range(2, int(n**0.5) + 1):
        if sieve[p]:
            sieve[p*p:n+1:p] = b"\x00" * (((n - p*p)//p) + 1)
    return [i for i in range(2, n + 1) if sieve[i]]


PRIMES = primes_upto(LIMIT)


def grammar_state(p: int) -> int:
    return p % 6


def potential(state: int) -> int:
    if state == 1:
        return 0
    if state == 5:
        return 1
    raise ValueError("mod-6 grammar only used from prime index n>=2")


def orientation(p: int, q: int) -> int:
    return potential(grammar_state(q)) - potential(grammar_state(p))


def tower_character(P: float, beta: float, gamma: float) -> complex:
    return cmath.exp(-complex(beta - 0.5, gamma) * math.log(P))


def edge_cocycle(P: float, Q: float, beta: float, gamma: float) -> complex:
    return tower_character(Q, beta, gamma) / tower_character(P, beta, gamma)


def path_cocycle(P: float, Q: float, beta: float, gamma: float) -> complex:
    return cmath.exp(-complex(beta - 0.5, gamma) * (math.log(Q) - math.log(P)))


def coboundary_partial(beta: float, gamma: float, N: int) -> complex:
    total = 0j
    stop = min(N, len(PRIMES) - 1)
    rho = complex(beta, gamma)
    for n in range(2, stop):
        p, q = PRIMES[n], PRIMES[n + 1]
        eps = orientation(p, q)
        if eps:
            total += eps * math.log(p) * cmath.exp(-rho * math.log(p))
    return total


def grid_tail_sup(beta0: float, gamma0: float, rb: float, rg: float,
                  n1: int, n2: int, nb: int = 5, ng: int = 7) -> tuple[float, tuple[float,float]]:
    best = -1.0
    where = (0.0, 0.0)
    for ib in range(nb):
        beta = beta0 - rb + 2 * rb * ib / (nb - 1)
        for ig in range(ng):
            gamma = gamma0 - rg + 2 * rg * ig / (ng - 1)
            tail = abs(coboundary_partial(beta, gamma, n2) - coboundary_partial(beta, gamma, n1))
            if tail > best:
                best = tail
                where = (beta, gamma)
    return best, where


def main() -> None:
    print("PROOF_PREMISE =", PROOF_PREMISE)
    print("PRIME_COUNT =", len(PRIMES))

    oriented = []
    for n in range(2, 14):
        p, q = PRIMES[n], PRIMES[n + 1]
        eps = orientation(p, q)
        oriented.append((p, q, eps, eps * eps))
    print("X1_ORIENTATION_ROWS =", oriented)

    max_comp_err = 0.0
    for beta in (0.3, 0.5, 0.7):
        for a, b, c in ((2, 10, 20), (3, 17, 31), (7, 25, 50)):
            P, Q, R = PRIMES[a], PRIMES[b], PRIMES[c]
            lhs = path_cocycle(P, R, beta, GAMMA)
            rhs = path_cocycle(P, Q, beta, GAMMA) * path_cocycle(Q, R, beta, GAMMA)
            max_comp_err = max(max_comp_err, abs(lhs-rhs))
    print("X2_MAX_COCYCLE_COMPOSITION_ERROR =", f"{max_comp_err:.3e}")

    max_reflect_err = 0.0
    for beta in (0.3, 0.5, 0.7):
        for n in range(2, 40):
            P, Q = PRIMES[n], PRIMES[n+1]
            k = edge_cocycle(P, Q, beta, GAMMA)
            kr = edge_cocycle(P, Q, 1-beta, GAMMA)
            max_reflect_err = max(max_reflect_err, abs(kr - 1/k.conjugate()))
    print("X3_MAX_REFLECTION_ERROR =", f"{max_reflect_err:.3e}")

    P, Q = 5, 11
    for beta in (0.3, 0.5, 0.7):
        k = tower_character(P,beta,GAMMA) / tower_character(Q,beta,GAMMA)
        kr = tower_character(P,1-beta,GAMMA) / tower_character(Q,1-beta,GAMMA)
        print("X4_CROSS_SCALE", beta,
              "abs=", f"{abs(k):.12f}", "reflect_abs=", f"{abs(kr):.12f}",
              "phase=", f"{cmath.phase(k):.12f}", "reflect_phase=", f"{cmath.phase(kr):.12f}",
              "distance=", f"{abs(k-kr):.12f}")

    for beta in (0.3, 0.5, 0.7):
        values = []
        for N in (100, 500, 2000, 10000, 17000):
            values.append((N, abs(coboundary_partial(beta, GAMMA, N))))
        print("X5_COBOUNDARY_PARTIAL_ABS", beta, values)

    for beta0 in (0.3, 0.5, 0.7):
        for n1, n2 in ((500,2000),(2000,10000),(10000,17000)):
            sup, where = grid_tail_sup(beta0,GAMMA,0.05,0.2,n1,n2)
            print("X6_COMPACT_TAIL_SUP", beta0, n1, n2, f"{sup:.12f}", where)

    v1 = (1+0j, 1+0j)
    v2 = (1+0j, 1j)
    E1 = abs(v1[0])**2 + abs(v1[1])**2
    E2 = abs(v2[0])**2 + abs(v2[1])**2
    H1 = v1[0] * v1[1].conjugate()
    H2 = v2[0] * v2[1].conjugate()
    print("X7_SCALAR_ENERGIES =", E1, E2)
    print("X7_HERMITIAN_CROSS =", H1, H2)

    max_generic_err = 0.0
    beta = 0.7
    for n in range(2, 50):
        P, Q = PRIMES[n], PRIMES[n+1]
        max_generic_err = max(max_generic_err,
                              abs(edge_cocycle(P,Q,beta,GAMMA)-path_cocycle(P,Q,beta,GAMMA)))
    print("X8_OFFLINE_GENERIC_MAX_IDENTITY_ERROR =", f"{max_generic_err:.3e}")


if __name__ == "__main__":
    main()
