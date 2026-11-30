#!/usr/bin/env python
"""TOUR 10AC — contrôle déterministe pré-enregistré.

Protocole : PROTOCOLE_PRE_ENREGISTRE.md (écrit AVANT exécution).
Aucun aléatoire. Aucune inférence statistique. Domaine fini fixé.

Certifie l'IMPLÉMENTATION de :
  Q1 RhGap.primeGapExactMellinTerm_full_lower_bound
  Q2 RhGap.midpoint_majorant_term_le_four_mul_primeGapExactMellinTerm  (constante 4)
  Q5 RhGap.primeGapMidpointError_eq_residual
  Q6 RhGap.primeGapMidpointError_eq_gap_family_sum / RhGap.theoremC

Q3, Q4, Q7, Q8 sont DESCRIPTIFS : aucun seuil, aucun verdict.
Une mesure finie n'est jamais une preuve universelle.
"""

from collections import defaultdict

from mpmath import mp, mpf, log

mp.dps = 50

N_PRIMES = 20001          # indices Lean p 0 .. p 20000
M_LO, M_HI = 1, 20000     # m parcourt Ico(1, 20000) -> 19999 indices
TOL_REL = mpf("1e-30")    # tolérance relative DÉCLARÉE AVANT EXÉCUTION
FACTOR = mpf(4)           # DÉRIVÉE de p_succ_le_two_mul (Bertrand), avant exécution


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


def violated(lhs, rhs):
    """lhs <= rhs viole-t-il la tolérance relative pré-enregistrée ?"""
    scale = max(mpf(1), abs(lhs), abs(rhs))
    return lhs - rhs > TOL_REL * scale


def main():
    primes = sieve(N_PRIMES)
    print("=" * 74)
    print("TOUR 10AC — CONTRÔLE DÉTERMINISTE PRÉ-ENREGISTRÉ")
    print("=" * 74)
    print(f"REAL_WORLD_DATA_SOURCE = suite canonique des premiers (crible déterministe)")
    print(f"FIXED_INPUT_RANGE      = {N_PRIMES} premiers, p 0 = {primes[0]}, "
          f"p {N_PRIMES - 1} = {primes[-1]}")
    print(f"PRECISION              = mpmath dps = {mp.dps}")
    print(f"TOL_REL                = {mp.nstr(TOL_REL, 5)}")
    print(f"FACTOR (pré-enregistré, dérivé de Bertrand) = {FACTOR}")
    print(f"RANDOMNESS_USED = false ; STATISTICAL_INFERENCE_USED = false")
    print()

    # theta(p k) cumulatif exact
    theta = [mpf(0)] * N_PRIMES
    acc = mpf(0)
    for k in range(N_PRIMES):
        acc += log(mpf(primes[k]))
        theta[k] = acc

    # R m = sum_{n < m} ((p(n+1) - p n) - log(p n))   (résidu cumulatif, Basic.lean)
    R = [mpf(0)] * N_PRIMES
    acc = mpf(0)
    for n in range(N_PRIMES - 1):
        acc += (mpf(primes[n + 1]) - mpf(primes[n])) - log(mpf(primes[n]))
        R[n + 1] = acc

    p0 = mpf(primes[0])

    q1_violations = 0
    q2_violations = 0
    q3_max = mpf(0)
    q3_argmax = -1
    q5_max_err = mpf(0)
    q5_argmax = -1
    q1_min_margin = None
    q1_argmin = -1
    s_exact = mpf(0)
    s_upper = mpf(0)
    s_lower = mpf(0)

    for m in range(M_LO, M_HI):
        a = mpf(primes[m])
        b = mpf(primes[m + 1])
        th = theta[m]
        gap = b - a

        mid = (a + b) / 2 - th
        N = gap * mid ** 2 + gap ** 3 / 12
        low = N / b ** 2
        upp = N / a ** 2
        exact = gap - 2 * th * log(b / a) + th ** 2 * (1 / a - 1 / b)

        s_exact += exact
        s_upper += upp
        s_lower += low

        # Q1 : LOW <= EXACT
        if violated(low, exact):
            q1_violations += 1
        margin = exact - low
        if q1_min_margin is None or margin < q1_min_margin:
            q1_min_margin = margin
            q1_argmin = m

        # Q2 : UPP <= 4 * EXACT
        if violated(upp, FACTOR * exact):
            q2_violations += 1

        # Q3 : ratio terme à terme
        if exact > 0:
            r = upp / exact
            if r > q3_max:
                q3_max = r
                q3_argmax = m

        # Q5 : mid == R m + p0 - log(p m) + gap/2
        rhs = R[m] + p0 - log(a) + gap / 2
        err = abs(mid - rhs) / max(mpf(1), abs(mid))
        if err > q5_max_err:
            q5_max_err = err
            q5_argmax = m

    print("--- Q1 : primeGapExactMellinTerm_full_lower_bound ---")
    print(f"Q1_FULL_LOWER_VIOLATIONS = {q1_violations} / {M_HI - M_LO}")
    print(f"  minimum margin (exact - low) = {mp.nstr(q1_min_margin, 10)} "
          f"at m = {q1_argmin}")
    print()

    print("--- Q2 : comparaison uniforme, constante 4 (Bertrand) ---")
    print(f"Q2_FACTOR_COMPARISON_VIOLATIONS = {q2_violations} / {M_HI - M_LO}")
    print()

    print("--- Q3 : fidélité terme à terme (DESCRIPTIF) ---")
    print(f"Q3_MAX_MIDPOINT_MAJORANT_OVER_EXACT_TERM = {mp.nstr(q3_max, 10)} "
          f"at m = {q3_argmax}")
    print()

    print("--- Q4 : fidélité collective (DESCRIPTIF) ---")
    print(f"  S_lower (FULL, 10AC) = {mp.nstr(s_lower, 12)}")
    print(f"  S_exact              = {mp.nstr(s_exact, 12)}")
    print(f"  S_upper (10AB)       = {mp.nstr(s_upper, 12)}")
    print(f"Q4_MIDPOINT_MAJORANT_SUM_OVER_EXACT_ENERGY = "
          f"{mp.nstr(s_upper / s_exact, 10)}")
    print(f"  (borne prouvée : 1 <= ratio <= 4)")
    print(f"  ratio S_exact / S_lower = {mp.nstr(s_exact / s_lower, 10)}")
    print()

    print("--- Q5 : primeGapMidpointError_eq_residual ---")
    print(f"Q5_MIDPOINT_TO_RESIDUAL_IDENTITY_ERROR = {mp.nstr(q5_max_err, 10)} "
          f"(max relatif, at m = {q5_argmax})")
    print(f"  seuil pré-enregistré TOL_REL = {mp.nstr(TOL_REL, 5)} -> "
          f"{'PASS' if q5_max_err <= TOL_REL else 'FAIL'}")
    print()

    # Q6 / Q7 : partition grammaticale exacte par familles d'écarts, à m = M_HI
    m_star = M_HI
    families = defaultdict(lambda: [0, mpf(0)])
    for n in range(m_star):
        d = primes[n + 1] - primes[n]
        contrib = (mpf(primes[n + 1]) - mpf(primes[n])) - log(mpf(primes[n]))
        families[d][0] += 1
        families[d][1] += contrib

    recomposed = mpf(0)
    for d in sorted(families):
        recomposed += families[d][1]
    q6_err = abs(recomposed - R[m_star]) / max(mpf(1), abs(R[m_star]))

    print("--- Q6 : partition grammaticale (theoremC) ---")
    print(f"  R {m_star}            = {mp.nstr(R[m_star], 12)}")
    print(f"  somme des familles    = {mp.nstr(recomposed, 12)}")
    print(f"Q6_GRAMMAR_PARTITION_RECONSTRUCTION_ERROR = {mp.nstr(q6_err, 10)} -> "
          f"{'PASS' if q6_err <= TOL_REL else 'FAIL'}")
    print()

    print("--- Q7 : contributions exactes par famille d'écart (DESCRIPTIF) ---")
    print(f"  nombre de familles d'écarts distinctes sur range {m_star} = "
          f"{len(families)}")
    print(f"  {'d':>5} {'card F_d':>10}  contribution exacte")
    for d in sorted(families):
        card, contrib = families[d]
        print(f"  {d:>5} {card:>10}  {mp.nstr(contrib, 12)}")
    print()

    # Q8 : contribution de bord à m = M_HI - 1
    m_b = M_HI - 1
    a_b = mpf(primes[m_b])
    b_b = mpf(primes[m_b + 1])
    boundary = p0 - log(a_b) + (b_b - a_b) / 2
    mid_b = (a_b + b_b) / 2 - theta[m_b]
    print("--- Q8 : contribution de bord (DESCRIPTIF) ---")
    print(f"Q8_EXACT_BOUNDARY_CONTRIBUTION (m = {m_b}) = {mp.nstr(boundary, 12)}")
    print(f"  mid({m_b})                = {mp.nstr(mid_b, 12)}")
    print(f"  R({m_b})                  = {mp.nstr(R[m_b], 12)}")
    print(f"  part relative du bord     = {mp.nstr(boundary / mid_b, 10)}")
    print()

    ok = (q1_violations == 0 and q2_violations == 0
          and q5_max_err <= TOL_REL and q6_err <= TOL_REL)
    print("=" * 74)
    print(f"CRITÈRE DE SUCCÈS PRÉ-ENREGISTRÉ : {'SUCCÈS' if ok else 'INVESTIGATION_REQUIRED'}")
    print("Statut de preuve INCHANGÉ : une mesure finie n'est pas une preuve universelle.")
    print("=" * 74)


if __name__ == "__main__":
    main()
