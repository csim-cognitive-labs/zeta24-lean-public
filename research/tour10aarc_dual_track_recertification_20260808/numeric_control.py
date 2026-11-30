#!/usr/bin/env python
"""TOUR 10AA-RC — contrôle déterministe chiffré du chaînon TRACK-A.

Protocole pré-enregistré : NUMERIC_PROTOCOL_PREREGISTERED.md (écrit avant ce script).

Teste les théorèmes Lean C1..C4 de
  formalization/rh_gap_criterion/RhGapCriterion/Round26B4PrimeGapExactMellinCancellation.lean
sur de VRAIS nombres premiers, puis MESURE (sans conclure) la quantité du verrou
`PrimeGapExactMellinSubexponential`.

Aucun aléatoire. Aucune inférence statistique. Aucun échantillonnage.
"""

import json
import sys
from pathlib import Path

import mpmath as mp
from sympy import sieve

mp.mp.dps = 50

M_MAX = 20000           # p m pour m dans [1, M_MAX]
M_QUAD = 2000           # plage de la vérification par quadrature (C1)
CHASLES_RANGES = [(1, 50), (100, 400), (1000, 1500)]   # C4, bornes fixées d'avance
ENERGY_CHECKPOINTS = [10, 100, 1000, 5000, 10000, 20000]
TOL_REL = mp.mpf("1e-12")

OUT = Path(__file__).parent / "numeric_control_results.json"


def build_primes(n_needed):
    """p 0 = 2, p 1 = 3, ... — indexation du dépôt (Basic.lean: p_zero, p_one)."""
    sieve.extend_to_no(n_needed + 2)
    return [mp.mpf(int(q)) for q in sieve._list[: n_needed + 2]]


def build_theta(primes):
    """theta_cum[i] = chebyshevθ(p i) = somme des log q pour q premier <= p i."""
    out = []
    acc = mp.mpf(0)
    for q in primes:
        acc += mp.log(q)
        out.append(acc)
    return out


def term(primes, theta, m):
    """primeGapExactMellinTerm m — la formule EXACTE du fichier Lean."""
    a, b, c = primes[m], primes[m + 1], theta[m]
    return (b - a) - 2 * c * mp.log(b / a) + c**2 * (1 / a - 1 / b)


def midpoint_error(primes, theta, m):
    return (primes[m] + primes[m + 1]) / 2 - theta[m]


def lower_bound(primes, theta, m):
    a, b = primes[m], primes[m + 1]
    return (b - a) * midpoint_error(primes, theta, m) ** 2 / b**2


def integral_on_gap(primes, theta, m):
    """Quadrature indépendante de ∫ (t - θ(p m))²/t² dt sur [p m, p(m+1)]."""
    a, b, c = primes[m], primes[m + 1], theta[m]
    return mp.quad(lambda t: (t - c) ** 2 / t**2, [a, b])


def main():
    primes = build_primes(M_MAX)
    theta = build_theta(primes)

    res = {
        "tour": "10AA-RC",
        "protocol": "NUMERIC_PROTOCOL_PREREGISTERED.md",
        "randomness_used": False,
        "statistical_inference_used": False,
        "mp_dps": mp.mp.dps,
        "indexing_check": {"p0": int(primes[0]), "p1": int(primes[1]), "p2": int(primes[2])},
        "m_max": M_MAX,
        "m_quad": M_QUAD,
        "tolerance_relative": "1e-12",
    }

    # ---- C1 : identité exacte terme <-> intégrale (quadrature indépendante) ----
    worst_rel, worst_m = mp.mpf(0), None
    for m in range(1, M_QUAD + 1):
        t_closed = term(primes, theta, m)
        t_quad = integral_on_gap(primes, theta, m)
        denom = max(mp.mpf(1), abs(t_quad))
        rel = abs(t_quad - t_closed) / denom
        if rel > worst_rel:
            worst_rel, worst_m = rel, m
    res["C1"] = {
        "theorem": "thetaLocalEnergy_prime_gap_exact",
        "range": [1, M_QUAD],
        "max_relative_error": mp.nstr(worst_rel, 8),
        "argmax_m": worst_m,
        "pass": bool(worst_rel <= TOL_REL),
    }

    # ---- C2 : positivité de chaque terme ----
    neg = [m for m in range(1, M_MAX) if term(primes, theta, m) < 0]
    res["C2"] = {
        "theorem": "primeGapExactMellinTerm_nonneg",
        "range": [1, M_MAX],
        "count_negative": len(neg),
        "first_negative_m": neg[0] if neg else None,
        "pass": len(neg) == 0,
    }

    # ---- C3 : minoration par le terme du point milieu ----
    viol, worst_slack, worst_slack_m = [], None, None
    for m in range(1, M_MAX):
        t = term(primes, theta, m)
        lo = lower_bound(primes, theta, m)
        if lo > t:
            viol.append(m)
        slack = t - lo
        if worst_slack is None or slack < worst_slack:
            worst_slack, worst_slack_m = slack, m
    res["C3"] = {
        "theorem": "primeGapExactMellinTerm_lower_bound",
        "range": [1, M_MAX],
        "count_violations": len(viol),
        "min_slack_term_minus_lower": mp.nstr(worst_slack, 8),
        "argmin_m": worst_slack_m,
        "pass": len(viol) == 0,
    }

    # ---- C4 : recomposition de Chasles ----
    chasles = []
    for (m0, m1) in CHASLES_RANGES:
        s = mp.fsum(term(primes, theta, k) for k in range(m0, m1))
        tot = mp.fsum(integral_on_gap(primes, theta, k) for k in range(m0, m1))
        rel = abs(tot - s) / max(mp.mpf(1), abs(tot))
        chasles.append({
            "m0": m0, "m1": m1,
            "sum_of_terms": mp.nstr(s, 20),
            "integral_total": mp.nstr(tot, 20),
            "relative_error": mp.nstr(rel, 8),
            "pass": bool(rel <= TOL_REL),
        })
    res["C4"] = {
        "theorem": "theta_mellin_prime_bracket_exact",
        "ranges": chasles,
        "pass": all(c["pass"] for c in chasles),
    }

    # ---- M1 : MESURE de la quantité du verrou (aucune conclusion) ----
    cum, energy_pts, idx = mp.mpf(0), [], 0
    checkpoints = sorted(ENERGY_CHECKPOINTS)
    for m in range(1, M_MAX):
        cum += term(primes, theta, m)
        if idx < len(checkpoints) and m + 1 == checkpoints[idx]:
            M = checkpoints[idx]
            pM = primes[M]
            energy_pts.append({
                "M": M,
                "p_M": int(pM),
                "U_eq_log_pM": mp.nstr(mp.log(pM), 10),
                "energy_1_M": mp.nstr(cum, 15),
                "energy_over_log_pM": mp.nstr(cum / mp.log(pM), 10),
                "energy_over_pM": mp.nstr(cum / pM, 10),
                "energy_over_sqrt_pM": mp.nstr(cum / mp.sqrt(pM), 10),
            })
            idx += 1
    res["M1"] = {
        "object": "primeGapExactMellinEnergy 1 M",
        "note": ("MESURE PURE. Ne prouve ni ne refute PrimeGapExactMellinSubexponential "
                 "(enonce universel en epsilon et U). Aucune extrapolation."),
        "checkpoints": energy_pts,
    }

    res["all_tests_pass"] = all(res[k]["pass"] for k in ("C1", "C2", "C3", "C4"))
    res["final_status"] = (
        "LEAN_AND_NUMERIC_RESULTS_AGREE" if res["all_tests_pass"] else "INVESTIGATION_REQUIRED"
    )

    OUT.write_text(json.dumps(res, indent=2, sort_keys=True))
    print(json.dumps(res, indent=2, sort_keys=True))
    return 0 if res["all_tests_pass"] else 1


if __name__ == "__main__":
    sys.exit(main())
