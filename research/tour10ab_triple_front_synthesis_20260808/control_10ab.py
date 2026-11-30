#!/usr/bin/env python
"""TOUR 10AB — contrôle déterministe des nouveaux théorèmes FRONT A.

Protocole pré-enregistré : PROTOCOLE_PRE_ENREGISTRE.md
Aucun aléatoire. Aucune inférence statistique. Domaine fini fixé.

Certifie l'IMPLÉMENTATION de :
  RhGap.primeGapExactMellinTerm_upper_bound          (C5)
  RhGap.primeGapExactMellinTerm_sandwich             (C6)
  RhGap.primeGapExactMellinEnergy_le_midpoint_majorant (C8)
"""

from mpmath import mp, mpf, log

mp.dps = 50

N_PRIMES = 20001  # indices Lean p 0 .. p 20000
M_LO, M_HI = 1, 20000  # m parcourt Ico(1, 20000)
TOL = mpf("1e-40")


def sieve(n_primes):
    """Crible d'Ératosthène déterministe : les n_primes premiers nombres premiers."""
    limit = 300000
    while True:
        flag = bytearray([1]) * (limit + 1)
        flag[0] = flag[1] = 0
        i = 2
        while i * i <= limit:
            if flag[i]:
                flag[i * i:: i] = bytearray(len(flag[i * i:: i]))
            i += 1
        primes = [i for i in range(limit + 1) if flag[i]]
        if len(primes) >= n_primes:
            return primes[:n_primes]
        limit *= 2


def main():
    primes = sieve(N_PRIMES)
    print(f"REAL_WORLD_DATA: {N_PRIMES} premiers réels, p 0 = {primes[0]}, "
          f"p {N_PRIMES - 1} = {primes[-1]}")
    print(f"PRECISION: mpmath dps = {mp.dps}")

    # theta(p k) cumulatif exact
    theta = [mpf(0)] * N_PRIMES
    acc = mpf(0)
    for k in range(N_PRIMES):
        acc += log(mpf(primes[k]))
        theta[k] = acc

    c5_violations = 0
    c6_violations = 0
    max_ratio_upper_lower = mpf(0)
    argmax_ratio = -1
    max_ratio_upper_exact = mpf(0)
    argmax_ue = -1
    min_margin_c5 = None
    argmin_c5 = -1
    s_exact = mpf(0)
    s_upper = mpf(0)

    for m in range(M_LO, M_HI):
        a = mpf(primes[m])
        b = mpf(primes[m + 1])
        c = theta[m]
        g = b - a
        E = (a + b) / 2 - c

        T = (b - a) - 2 * c * log(b / a) + c ** 2 * (1 / a - 1 / b)
        LOWER = g * E ** 2 / b ** 2
        UPPER = (g * E ** 2 + g ** 3 / 12) / a ** 2

        margin = UPPER - T
        if margin < -TOL * max(abs(UPPER), mpf(1)):
            c5_violations += 1
        if min_margin_c5 is None or margin < min_margin_c5:
            min_margin_c5 = margin
            argmin_c5 = m

        if not (LOWER - TOL * max(abs(LOWER), mpf(1)) <= T <= UPPER + TOL * max(abs(UPPER), mpf(1))):
            c6_violations += 1

        if LOWER > 0:
            r = UPPER / LOWER
            if r > max_ratio_upper_lower:
                max_ratio_upper_lower, argmax_ratio = r, m
        if T > 0:
            r2 = UPPER / T
            if r2 > max_ratio_upper_exact:
                max_ratio_upper_exact, argmax_ue = r2, m

        s_exact += T
        s_upper += UPPER

    print()
    print("C5 primeGapExactMellinTerm_upper_bound:")
    print(f"  violations = {c5_violations} / {M_HI - M_LO}")
    print(f"  minimum margin (UPPER - T) = {mp.nstr(min_margin_c5, 8)}")
    print(f"  argmin m = {argmin_c5}")
    print()
    print("C6 primeGapExactMellinTerm_sandwich:")
    print(f"  violations = {c6_violations} / {M_HI - M_LO}")
    print()
    print("C7 serrage de l'encadrement (descriptif, non-falsifiant):")
    print(f"  max UPPER/LOWER = {mp.nstr(max_ratio_upper_lower, 8)} at m = {argmax_ratio}")
    print(f"  max UPPER/T     = {mp.nstr(max_ratio_upper_exact, 8)} at m = {argmax_ue}")
    print()
    print("C8 primeGapExactMellinEnergy_le_midpoint_majorant:")
    print(f"  S_exact(1,{M_HI}) = {mp.nstr(s_exact, 12)}")
    print(f"  S_upper(1,{M_HI}) = {mp.nstr(s_upper, 12)}")
    print(f"  S_exact <= S_upper : {bool(s_exact <= s_upper)}")
    print(f"  ratio S_upper/S_exact = {mp.nstr(s_upper / s_exact, 8)}")
    print()
    print("RANDOMNESS_USED = false")
    print("STATISTICAL_INFERENCE_USED = false")
    ok = (c5_violations == 0 and c6_violations == 0 and s_exact <= s_upper)
    print(f"ALL_PREREGISTERED_CRITERIA_MET = {ok}")


if __name__ == "__main__":
    main()
