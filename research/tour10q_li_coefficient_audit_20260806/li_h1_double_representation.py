#!/usr/bin/env python3
"""TOUR 10Q — audit H1 : double représentation exacte des coefficients globaux de type Li.

AUTORITE SEMANTIQUE LUE = true
PREFLIGHT P1-P12 = PASS

Objet mathématique étudié
-------------------------
La famille de quantités globales `lambda_n` de Li, définie sur la fonction complète

    xi(s) = (1/2) * s * (s - 1) * pi^(-s/2) * Gamma(s/2) * zeta(s)

par

    lambda_n = (1/(n-1)!) * d^n/ds^n [ s^(n-1) * log xi(s) ] | s = 1.

Trois représentations sont recalculées indépendamment et comparées :

  A. representation par derivees        : coefficients de Taylor de log xi(1/(1-z)) en z = 0
  B. representation par la constellation: somme sur le multiensemble complet des zeros
                                          non triviaux, conjugues apparies, multiplicites incluses
  C. representation par l'histoire des  : terme de tendance + terme oscillant construit sur
     nombres premiers                     les constantes eta_j, elles-memes recalculees comme
                                          limite regularisee de sommes de von Mangoldt sur les
                                          puissances de nombres premiers.

Aucune valeur n'est ecrite a la main. Toute sortie provient de ce script.
"""

from __future__ import annotations

import hashlib
import json
import math
import os
import sys
import time
from pathlib import Path

import numpy as np
from mpmath import mp, mpf, mpc, binomial, euler, gamma, log, pi, quad, zeta, zetazero

HERE = Path(__file__).resolve().parent
DPS = 40
mp.dps = DPS

NMAX = 12          # indices n audites
NZEROS = 100       # membres de la constellation (paires conjuguees) pour la representation B
PRIME_N = 10 ** 7  # borne de l'histoire des nombres premiers pour la representation C


# --------------------------------------------------------------------------------------
# A. representation par derivees
# --------------------------------------------------------------------------------------

def log_xi(s):
    """log xi(s) avec xi(s) = (1/2) s (s-1) pi^(-s/2) Gamma(s/2) zeta(s)."""
    return (
        log(mpf(1) / 2)
        + log(s)
        + log((s - 1) * zeta(s))
        - (s / 2) * log(pi)
        + log(gamma(s / 2))
    )


def taylor_coeffs_of_g(nmax, radius):
    """Coefficients de Taylor a_k de g(z) = log xi(1/(1-z)) en z = 0, par integrale de Cauchy."""
    def g(z):
        return log_xi(1 / (1 - z))

    coeffs = []
    for k in range(nmax + 1):
        def integrand(theta, k=k):
            z = radius * mp.exp(mpc(0, 1) * theta)
            return g(z) * mp.exp(-mpc(0, 1) * k * theta)

        val = quad(integrand, [0, 2 * pi]) / (2 * pi * radius ** k)
        coeffs.append(val)
    return coeffs


def lambda_from_derivatives(nmax, radius=mpf("0.35")):
    """lambda_n via les coefficients de Taylor : test de l'identite lambda_n = n * a_n."""
    a = taylor_coeffs_of_g(nmax, radius)
    return {n: (a[n] * n).real for n in range(1, nmax + 1)}, a


# --------------------------------------------------------------------------------------
# B. representation par la constellation complete
# --------------------------------------------------------------------------------------

def load_zeros(count):
    """Hauteurs des zeros non triviaux, source = mpmath.zetazero (Riemann-Siegel/ Gram)."""
    cache = HERE / f"zeta_zeros_{count}_dps{DPS}.json"
    if cache.exists():
        heights = [mpf(h) for h in json.loads(cache.read_text())]
    else:
        heights = [zetazero(k).imag for k in range(1, count + 1)]
        cache.write_text(json.dumps([mp.nstr(h, DPS) for h in heights], indent=1))
    return heights


def lambda_from_constellation(nmax, heights):
    """lambda_n = sum over rho de [1 - (1 - 1/rho)^n].

    Prescription de sommation : les membres sont apparies avec leur conjugue, ce qui est la
    prescription symetrique lim_{T->inf} sum_{|Im rho| <= T}. Les multiplicites sont celles du
    multiensemble (toutes simples dans la plage utilisee). Aucune moitie n'est selectionnee :
    chaque paire {rho, conj(rho)} entre exactement une fois avec ses deux membres.
    """
    out = {}
    partials = {}
    for n in range(1, nmax + 1):
        total = mpf(0)
        trace = []
        for t in heights:
            rho = mpc(mpf(1) / 2, t)
            term = (1 - (1 - 1 / rho) ** n) + (1 - (1 - 1 / rho.conjugate()) ** n)
            total += term.real
            trace.append(total)
        out[n] = total
        partials[n] = trace
    return out, partials


# --------------------------------------------------------------------------------------
# C. representation par l'histoire complete des nombres premiers
# --------------------------------------------------------------------------------------

def eta_from_laurent(jmax, radius=mpf("0.4")):
    """eta_j : coefficients de -zeta'(s)/zeta(s) - 1/(s-1) developpe en s = 1 + u."""
    def h(u):
        s = 1 + u
        return -mp.zeta(s, derivative=1) / zeta(s) - 1 / u

    coeffs = []
    for j in range(jmax + 1):
        def integrand(theta, j=j):
            u = radius * mp.exp(mpc(0, 1) * theta)
            return h(u) * mp.exp(-mpc(0, 1) * j * theta)

        coeffs.append((quad(integrand, [0, 2 * pi]) / (2 * pi * radius ** j)).real)
    return coeffs


def von_mangoldt_array(limit):
    """Lambda(m) pour m <= limit, par crible du plus petit facteur premier."""
    sieve = np.ones(limit + 1, dtype=bool)
    sieve[:2] = False
    for i in range(2, int(limit ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i:: i] = False
    primes = np.nonzero(sieve)[0]
    lam = np.zeros(limit + 1, dtype=np.float64)
    lam[primes] = np.log(primes.astype(np.float64))
    # puissances de nombres premiers p^k, k >= 2 : Lambda(p^k) = log p
    for p in primes:
        if p * p > limit:
            break
        lp = math.log(float(p))
        q = int(p) * int(p)
        while q <= limit:
            lam[q] = lp
            q *= int(p)
    return lam, primes


def eta_from_primes(jmax, limit, checkpoints):
    """eta_j recalcule depuis l'histoire des nombres premiers.

    eta_j = (-1)^j / j! * lim_{N->inf} [ sum_{m <= N} Lambda(m) (log m)^j / m
                                          - (log N)^(j+1) / (j+1) ]
    Les puissances de nombres premiers sont incluses via Lambda, jamais remplacees par une
    somme portant seulement sur les nombres premiers.
    """
    lam, _ = von_mangoldt_array(limit)
    idx = np.nonzero(lam > 0)[0]
    lam_nz = lam[idx].astype(np.float64)
    logs = np.log(idx.astype(np.float64))
    weight = lam_nz / idx.astype(np.float64)

    results = {}
    for N in checkpoints:
        sel = idx <= N
        w = weight[sel]
        lg = logs[sel]
        logN = math.log(N)
        row = []
        powj = np.ones_like(lg)
        for j in range(jmax + 1):
            raw = float(np.sum(w * powj))
            reg = raw - logN ** (j + 1) / (j + 1)
            row.append(((-1) ** j) * reg / math.factorial(j))
            powj = powj * lg
        results[N] = row
    return results


def lambda_from_primes(nmax, eta):
    """Terme de tendance + terme oscillant (forme arithmetique de type Bombieri-Lagarias).

    lambda_n = 1 - (n/2)(log(4 pi) + gamma)
               + sum_{j=2}^{n} (-1)^j C(n,j) (1 - 2^(-j)) zeta(j)
               - sum_{j=1}^{n} C(n,j) eta_{j-1}
    """
    out = {}
    for n in range(1, nmax + 1):
        trend = 1 - (mpf(n) / 2) * (log(4 * pi) + euler)
        for j in range(2, n + 1):
            trend += (-1) ** j * binomial(n, j) * (1 - mpf(2) ** (-j)) * zeta(j)
        osc = mpf(0)
        for j in range(1, n + 1):
            osc += binomial(n, j) * mpf(eta[j - 1])
        out[n] = trend - osc
    return out


# --------------------------------------------------------------------------------------

def sha256_of(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def main():
    t0 = time.time()
    report = {
        "tour": "10Q",
        "objet": "coefficients globaux de type Li",
        "precision_mpmath_dps": DPS,
        "nmax": NMAX,
        "constellation_members_pairs": NZEROS,
        "prime_history_limit": PRIME_N,
        "source_zeros": "mpmath.zetazero (mpmath 1.3.0)",
        "source_primes": "crible du plus petit facteur premier, von Mangoldt complet (puissances incluses)",
    }

    print("== A. representation par derivees ==", flush=True)
    lam_A, taylor_a = lambda_from_derivatives(NMAX)
    for n in range(1, NMAX + 1):
        print(f"  lambda_{n:<2} (derivees)     = {mp.nstr(lam_A[n], 25)}", flush=True)
    report["A_lambda"] = {str(n): mp.nstr(lam_A[n], 25) for n in lam_A}

    print("\n== B. representation par la constellation complete ==", flush=True)
    heights = load_zeros(NZEROS)
    lam_B5, _ = lambda_from_constellation(NMAX, heights[:5])
    lam_B, partials = lambda_from_constellation(NMAX, heights)
    for n in range(1, NMAX + 1):
        d5 = lam_B5[n] - lam_A[n]
        d100 = lam_B[n] - lam_A[n]
        print(
            f"  lambda_{n:<2} 5 membres={mp.nstr(lam_B5[n], 12)} ecart={mp.nstr(d5, 6)} | "
            f"100 membres={mp.nstr(lam_B[n], 12)} ecart={mp.nstr(d100, 6)}",
            flush=True,
        )
    report["B_lambda_5"] = {str(n): mp.nstr(lam_B5[n], 20) for n in lam_B5}
    report["B_lambda_100"] = {str(n): mp.nstr(lam_B[n], 20) for n in lam_B}
    report["B_minus_A_100"] = {str(n): mp.nstr(lam_B[n] - lam_A[n], 8) for n in lam_B}

    print("\n== C1. eta_j par developpement de -zeta'/zeta ==", flush=True)
    eta = eta_from_laurent(NMAX)
    for j, v in enumerate(eta):
        print(f"  eta_{j:<2} = {mp.nstr(v, 25)}", flush=True)
    report["C1_eta_laurent"] = [mp.nstr(v, 25) for v in eta]

    print("\n== C2. eta_j depuis l'histoire des nombres premiers ==", flush=True)
    checkpoints = [10 ** 4, 10 ** 5, 10 ** 6, PRIME_N]
    eta_p = eta_from_primes(NMAX, PRIME_N, checkpoints)
    for N in checkpoints:
        errs = [abs(float(eta[j]) - eta_p[N][j]) for j in range(min(6, NMAX + 1))]
        print(f"  N={N:<9} ecarts |eta_j(premiers) - eta_j(Laurent)| j=0..5 : "
              + ", ".join(f"{e:.3e}" for e in errs), flush=True)
    report["C2_eta_primes"] = {str(N): [repr(v) for v in eta_p[N]] for N in checkpoints}
    report["C2_eta_abs_error_vs_laurent"] = {
        str(N): [abs(float(eta[j]) - eta_p[N][j]) for j in range(NMAX + 1)] for N in checkpoints
    }

    print("\n== C3. lambda_n par la representation arithmetique ==", flush=True)
    lam_C = lambda_from_primes(NMAX, eta)
    lam_Cp = lambda_from_primes(NMAX, eta_p[PRIME_N])
    for n in range(1, NMAX + 1):
        print(
            f"  lambda_{n:<2} arith(Laurent)={mp.nstr(lam_C[n], 20)} "
            f"ecart/A={mp.nstr(lam_C[n] - lam_A[n], 6)} | "
            f"arith(premiers N=1e7)={mp.nstr(lam_Cp[n], 12)} "
            f"ecart/A={mp.nstr(lam_Cp[n] - lam_A[n], 6)}",
            flush=True,
        )
    report["C3_lambda_arith_laurent"] = {str(n): mp.nstr(lam_C[n], 25) for n in lam_C}
    report["C3_lambda_arith_primes"] = {str(n): mp.nstr(lam_Cp[n], 20) for n in lam_Cp}
    report["C3_minus_A"] = {str(n): mp.nstr(lam_C[n] - lam_A[n], 8) for n in lam_C}

    report["wall_clock_seconds"] = time.time() - t0
    out = HERE / "li_h1_double_representation.json"
    out.write_text(json.dumps(report, indent=2))
    print(f"\nARTEFACT = {out}")
    print(f"ARTEFACT_SHA256 = {sha256_of(out)}")
    print(f"SCRIPT_SHA256 = {sha256_of(__file__)}")
    zc = HERE / f"zeta_zeros_{NZEROS}_dps{DPS}.json"
    if zc.exists():
        print(f"ZEROS_FILE_SHA256 = {sha256_of(zc)}")
    print(f"WALL_CLOCK_SECONDS = {report['wall_clock_seconds']:.1f}")


if __name__ == "__main__":
    main()
