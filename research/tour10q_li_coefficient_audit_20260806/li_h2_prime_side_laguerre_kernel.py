#!/usr/bin/env python3
"""TOUR 10Q — audit H2 : representation exacte du cote de l'histoire des nombres premiers.

AUTORITE SEMANTIQUE LUE = true
PREFLIGHT P1-P12 = PASS

Le terme oscillant de la representation arithmetique de lambda_n est

    OSC(n) = sum_{j=1}^{n} C(n,j) eta_{j-1}

avec eta_{j-1} la constante de Stieltjes-Euler generalisee. Ce script verifie que OSC(n)
possede une representation exacte portant uniquement sur la fonction de von Mangoldt evaluee
sur les nombres premiers ET leurs puissances, avec un noyau polynomial explicite :

    OSC(n) = lim_{N -> inf} [ sum_{m <= N} (Lambda(m)/m) * L^(1)_{n-1}(log m)
                              - (1 - L_n(log N)) ]

ou L_n est le polynome de Laguerre et L^(1)_{n-1} le polynome de Laguerre associe.

Derivation auditee (aucune formule de memoire) :

    eta_{j-1} = ((-1)^(j-1) / (j-1)!) * lim_N [ sum_{m<=N} Lambda(m)(log m)^(j-1)/m
                                                 - (log N)^j / j ]

    sum_j C(n,j) * (-1)^(j-1) x^(j-1)/(j-1)!  =  -L_n'(x)  =  L^(1)_{n-1}(x)
    sum_j C(n,j) * (-1)^(j-1) y^j / j!        =  1 - L_n(y)

Le script verifie separement chacune de ces deux identites polynomiales, puis l'identite
arithmetique complete. Les puissances de nombres premiers ne sont jamais remplacees par une
somme portant seulement sur les nombres premiers.
"""

from __future__ import annotations

import hashlib
import json
import math
import time
from pathlib import Path

import numpy as np
from mpmath import mp, mpf, binomial, laguerre

HERE = Path(__file__).resolve().parent
DPS = 40
mp.dps = DPS

import sys
sys.path.insert(0, str(HERE))
from li_h1_double_representation import eta_from_laurent, von_mangoldt_array  # noqa: E402

NMAX = 10
PRIME_N = 10 ** 7


def P_coeffs(n):
    """Coefficients (en x^(j-1)) de P_n(x) = sum_{j=1}^n C(n,j)(-1)^(j-1) x^(j-1)/(j-1)!."""
    return [float(binomial(n, j) * (-1) ** (j - 1) / math.factorial(j - 1))
            for j in range(1, n + 1)]


def Q_coeffs(n):
    """Coefficients (en y^j, j=1..n) de Q_n(y) = sum_{j=1}^n C(n,j)(-1)^(j-1) y^j / j!."""
    return [float(binomial(n, j) * (-1) ** (j - 1) / math.factorial(j))
            for j in range(1, n + 1)]


def polyval_asc(coeffs, x):
    """Horner sur des coefficients en ordre ascendant, coeffs[k] * x^k."""
    acc = np.zeros_like(x)
    for c in reversed(coeffs):
        acc = acc * x + c
    return acc


def main():
    t0 = time.time()
    report = {"tour": "10Q", "precision_mpmath_dps": DPS, "prime_history_limit": PRIME_N}

    print("== H2.a identites polynomiales exactes ==", flush=True)
    poly = {}
    for n in range(1, NMAX + 1):
        # P_n(x) doit valoir le polynome de Laguerre associe L^(1)_{n-1}(x)
        errP = max(
            abs(mpf(polyval_asc(P_coeffs(n), np.array([float(x)]))[0])
                - laguerre(n - 1, 1, mpf(x)))
            for x in ("0.5", "1.5", "3.0", "7.0", "12.0")
        )
        # Q_n(y) doit valoir 1 - L_n(y)
        errQ = max(
            abs(mpf(polyval_asc([0.0] + Q_coeffs(n), np.array([float(y)]))[0])
                - (1 - laguerre(n, 0, mpf(y))))
            for y in ("0.5", "1.5", "3.0", "7.0", "12.0")
        )
        poly[str(n)] = {"max_err_P_vs_Laguerre_assoc": mp.nstr(errP, 6),
                        "max_err_Q_vs_1_minus_Laguerre": mp.nstr(errQ, 6)}
        print(f"  n={n:<3} |P_n - L^(1)_(n-1)| <= {mp.nstr(errP,6):<12} "
              f"|Q_n - (1 - L_n)| <= {mp.nstr(errQ,6)}", flush=True)
    report["H2a_polynomial_identities"] = poly

    print("\n== H2.b identite arithmetique complete sur l'histoire des nombres premiers ==",
          flush=True)
    eta = eta_from_laurent(NMAX)
    lam_arr, _ = von_mangoldt_array(PRIME_N)
    idx = np.nonzero(lam_arr > 0)[0]
    weight = lam_arr[idx] / idx.astype(np.float64)
    logs = np.log(idx.astype(np.float64))

    checkpoints = [10 ** 5, 10 ** 6, PRIME_N]
    arith = {}
    for n in range(1, NMAX + 1):
        osc_ref = sum(binomial(n, j) * mpf(eta[j - 1]) for j in range(1, n + 1))
        row = {"OSC_reference_eta": mp.nstr(osc_ref, 20)}
        line = f"  n={n:<3} OSC(eta)={mp.nstr(osc_ref,12):>16}"
        for N in checkpoints:
            sel = idx <= N
            s = float(np.sum(weight[sel] * polyval_asc(P_coeffs(n), logs[sel])))
            counter = polyval_asc([0.0] + Q_coeffs(n), np.array([math.log(N)]))[0]
            val = s - counter
            row[f"N={N}"] = {"valeur": repr(val), "ecart": repr(float(osc_ref) - val)}
            line += f" | N={N}: {val:.6f} ecart={float(osc_ref) - val:+.2e}"
        arith[str(n)] = row
        print(line, flush=True)
    report["H2b_arithmetic_identity"] = arith

    report["wall_clock_seconds"] = time.time() - t0
    out = HERE / "li_h2_prime_side_laguerre_kernel.json"
    out.write_text(json.dumps(report, indent=2))
    print(f"\nARTEFACT = {out}")
    print(f"ARTEFACT_SHA256 = {hashlib.sha256(out.read_bytes()).hexdigest()}")
    print(f"SCRIPT_SHA256 = {hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}")
    print(f"WALL_CLOCK_SECONDS = {report['wall_clock_seconds']:.1f}")


if __name__ == "__main__":
    main()
