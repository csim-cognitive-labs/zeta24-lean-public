#!/usr/bin/env python
"""Tour 10AJ — exercise the already-compiled lossless rigidities.

E-A : individual row fingerprints on real prime transitions.
E-B : reflected pair OFF vs matched ON controls, at the COMPLEX level.
E-D : the compiled terminal relation P = ReflectedPairRatioScaleInvariant.

PROOF_PREMISE = false for every number produced here.
Formulas are literal transcriptions of the Lean definitions; see PREREGISTRATION.md.
"""

import json

from mpmath import mp, mpc, mpf, exp, log, conj, zetazero, fabs
from sympy import prime

mp.dps = 50

# ---------------------------------------------------------------- Lean mirrors


def term(x, rho, mult=1):
    """nontrivialZeroResidueTerm x rho = -m * x^rho / (rho*(rho+1))."""
    return -mpf(mult) * mp.power(mpf(x), rho) / (rho * (rho + 1))


def step(rho, n, k, mult=1):
    """zeroPrimeStepContribution rho n k."""
    return term(prime(n + k + 2), rho, mult) - term(prime(n + k + 1), rho, mult)


def reflect(rho):
    """reflectConjZero rho = 1 - conj rho."""
    return 1 - conj(rho)


def vsc(rho, a):
    """voiceScaleCharacter rho a = exp((rho - 1/2) * a)."""
    return exp((rho - mpf(1) / 2) * a)


def ratio(rho, x, mult=1):
    """reflectedPairRatio rho x = term(x, reflect rho) / term(x, rho)."""
    return term(x, reflect(rho), mult) / term(x, rho, mult)


# ---------------------------------------------------------------- experiments

results = {}


def exp_A(n_zeros, K):
    """Distinct zeros keep distinct rows; row identity stable as K grows."""
    gammas = [zetazero(i).imag for i in range(1, n_zeros + 1)]
    rhos = [mpc(mpf(1) / 2, g) for g in gammas]
    rows = [[step(r, 0, k) for k in range(K)] for r in rhos]

    min_sep = None
    collisions = 0
    for i in range(len(rows)):
        for j in range(i + 1, len(rows)):
            d = max(fabs(rows[i][k] - rows[j][k]) for k in range(K))
            if d == 0:
                collisions += 1
            min_sep = d if min_sep is None else min(min_sep, d)

    # Row identity stability: already distinct at K = 1?
    distinct_at_K1 = all(
        rows[i][0] != rows[j][0]
        for i in range(len(rows))
        for j in range(i + 1, len(rows))
    )
    return {
        "n_zeros": n_zeros,
        "K": K,
        "pairs": len(rows) * (len(rows) - 1) // 2,
        "row_collisions": collisions,
        "min_row_separation": mp.nstr(min_sep, 8),
        "distinct_already_at_K1": distinct_at_K1,
    }


BETAS_OFF = [mpf("0.30"), mpf("0.40"), mpf("0.45"),
             mpf("0.55"), mpf("0.60"), mpf("0.70")]


def exp_B(n_zeros=5, K=8):
    """OFF perturbations vs exactly matched ON controls, complex level."""
    gammas = [zetazero(i).imag for i in range(1, n_zeros + 1)]
    off, on = [], []

    for g in gammas:
        # ON control: same height, on the line.
        r_on = mpc(mpf(1) / 2, g)
        d_on = max(fabs(step(r_on, 0, k) - step(reflect(r_on), 0, k))
                   for k in range(K))
        on.append({"beta": "0.5", "gamma": mp.nstr(g, 10),
                   "max_pair_row_gap": mp.nstr(d_on, 8)})

        for b in BETAS_OFF:
            r = mpc(b, g)
            d = max(fabs(step(r, 0, k) - step(reflect(r), 0, k))
                    for k in range(K))
            off.append({"beta": str(b), "gamma": mp.nstr(g, 10),
                        "max_pair_row_gap": mp.nstr(d, 8)})

    return {
        "K": K,
        "ON_all_exactly_zero": all(mpf(r["max_pair_row_gap"]) == 0 for r in on),
        "OFF_all_strictly_positive": all(
            mpf(r["max_pair_row_gap"]) > 0 for r in off),
        "ON": on,
        "OFF_sample": off[: len(BETAS_OFF)],
    }


LAMBDAS = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]
X0 = 2


def V(rho):
    """V(rho) = max over the lambda grid of |ratio(rho, lam*x0) - ratio(rho, x0)|."""
    base = ratio(rho, X0)
    return max(fabs(ratio(rho, lam * X0) - base) for lam in LAMBDAS)


def exp_D(n_zeros=5):
    """Test the compiled terminal relation P on ON controls and OFF perturbations."""
    gammas = [zetazero(i).imag for i in range(1, n_zeros + 1)]
    on, off = [], []

    for g in gammas:
        v_on = V(mpc(mpf(1) / 2, g))
        on.append({"beta": "0.5", "gamma": mp.nstr(g, 10), "V": mp.nstr(v_on, 8)})
        for b in BETAS_OFF:
            v = V(mpc(b, g))
            off.append({"beta": str(b), "gamma": mp.nstr(g, 10),
                        "V": mp.nstr(v, 8), "abs_2re_minus_1": mp.nstr(fabs(2 * b - 1), 6)})

    # Monotonicity of V in |2 Re rho - 1|, at fixed height (pre-registered prediction).
    g0 = gammas[0]
    by_dist = sorted(
        [(fabs(2 * b - 1), V(mpc(b, g0))) for b in BETAS_OFF], key=lambda t: t[0])
    monotone = all(by_dist[i][1] <= by_dist[i + 1][1] for i in range(len(by_dist) - 1))

    # Diagnosis of the pre-registered monotonicity prediction (reported whether
    # it passes or fails; NOT a post-hoc replacement of the PASS criterion).
    exponent_law_dev = max(
        fabs(ratio(mpc(b, g0), x)
             - ((mpc(b, g0) * (mpc(b, g0) + 1))
                / (reflect(mpc(b, g0)) * (reflect(mpc(b, g0)) + 1)))
             * mp.power(x, 1 - 2 * b))
        for b in BETAS_OFF for x in [2, 3, 5, 7, 11])

    # The PAIR is unordered; V is an ORDERED quotient. Symmetrised form, reported
    # as a POST-HOC observation only.
    sym = sorted([(fabs(2 * b - 1), max(V(mpc(b, g0)), V(reflect(mpc(b, g0)))))
                  for b in BETAS_OFF], key=lambda t: t[0])
    sym_monotone = all(sym[i][1] <= sym[i + 1][1] for i in range(len(sym) - 1))

    return {
        "lambda_grid": LAMBDAS,
        "x0": X0,
        "exponent_law_max_deviation": mp.nstr(exponent_law_dev, 6),
        "posthoc_symmetrised_V_monotone": sym_monotone,
        "ON_all_exactly_zero": all(mpf(r["V"]) == 0 for r in on),
        "OFF_all_strictly_positive": all(mpf(r["V"]) > 0 for r in off),
        "V_monotone_in_distance_to_line": monotone,
        "ON": on,
        "OFF": off,
    }


if __name__ == "__main__":
    results["E-A_5"] = exp_A(5, 12)
    results["E-A_100"] = exp_A(100, 6)
    results["E-B"] = exp_B()
    results["E-D"] = exp_D()

    verdict = {
        "EA_no_row_collisions": (results["E-A_5"]["row_collisions"] == 0
                                 and results["E-A_100"]["row_collisions"] == 0),
        "EB_pass": (results["E-B"]["ON_all_exactly_zero"]
                    and results["E-B"]["OFF_all_strictly_positive"]),
        "ED_pass": (results["E-D"]["ON_all_exactly_zero"]
                    and results["E-D"]["OFF_all_strictly_positive"]),
        "ED_prediction_monotone": results["E-D"]["V_monotone_in_distance_to_line"],
        "PROOF_PREMISE": False,
    }
    results["VERDICT"] = verdict

    with open("RESULTS.json", "w") as f:
        json.dump(results, f, indent=2)
    print(json.dumps(verdict, indent=2))
    print(json.dumps({k: v for k, v in results.items()
                      if k.startswith("E-A")}, indent=2))
