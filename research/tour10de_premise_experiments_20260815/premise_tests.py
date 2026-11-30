"""Tour 10DE — test experimental de CHAQUE premisse du squelette TDD (Tour 10DD).

Premisses testees :

  S1  NontrivialZeroInStrip            0 < Re rho < 1 pour les zeros non triviaux
  S2  PrimeChannelRegularityBudget     residu echelonne sous le seuil d'integralite 1
  S3  ChebyshevErrorExponent theta     |psi(x) - x| <= C x^theta        <-- LE TEST CRITIQUE
  S4  P4 positivite canal combine      Lambda(n)(1 + chi3(n)) >= 0, et ce que devient
                                       cette positivite apres retrait du pole

Aucune experience ne devient un theoreme. Les verdicts sont des MESURES.

Usage :  ./venv/bin/python premise_tests.py
"""

import json

import mpmath as mp

mp.mp.dps = 25
OUT = {}


# ---------------------------------------------------------------------------
# Sieve + fonction de Chebyshev psi
# ---------------------------------------------------------------------------
def primes_upto(n):
    sieve = bytearray([1]) * (n + 1)
    sieve[0:2] = b"\x00\x00"
    i = 2
    while i * i <= n:
        if sieve[i]:
            sieve[i * i:: i] = bytearray(len(sieve[i * i:: i]))
        i += 1
    return [i for i in range(2, n + 1) if sieve[i]]


X = 2_000_000
P = primes_upto(X)

# toutes les puissances de premiers <= X, avec leur poids Lambda = log p
import math

prime_powers = []
for p in P:
    q, lp = p, math.log(p)
    while q <= X:
        prime_powers.append((q, lp))
        q *= p
prime_powers.sort()


# ---------------------------------------------------------------------------
# S3 — LE TEST CRITIQUE : quel exposant theta est reellement admissible ?
#
# On calcule, aux points de saut (ou |psi(x)-x| est extremal), le rapport
#     R_theta(x) = |psi(x) - x| / x^theta
# et on regarde s'il reste borne ou s'il croit avec x.
# ---------------------------------------------------------------------------
THETAS = [0.50, 0.505, 0.51, 0.52, 0.55, 0.60]
# fenetres dyadiques pour voir la TENDANCE, pas seulement le max global
WINDOWS = [(10**3, 10**4), (10**4, 10**5), (10**5, 10**6), (10**6, 2 * 10**6)]

running = 0.0
maxima = {t: {w: 0.0 for w in WINDOWS} for t in THETAS}
for q, lp in prime_powers:
    # juste avant le saut
    before = running - q
    running += lp
    after = running - q
    for w in WINDOWS:
        if w[0] <= q < w[1]:
            for t in THETAS:
                d = q ** t
                m = max(abs(before) / d, abs(after) / d)
                if m > maxima[t][w]:
                    maxima[t][w] = m

s3 = {}
for t in THETAS:
    vals = [maxima[t][w] for w in WINDOWS]
    s3[f"theta={t}"] = {
        "max_ratio_par_fenetre": [round(v, 5) for v in vals],
        "croissant": bool(all(vals[i] <= vals[i + 1] for i in range(len(vals) - 1))),
        "ratio_derniere/premiere": round(vals[-1] / vals[0], 4) if vals[0] > 0 else None,
    }

OUT["S3_chebyshev_exponent"] = {
    "X": X,
    "fenetres": [list(w) for w in WINDOWS],
    "resultats": s3,
    "note": (
        "Si le max par fenetre CROIT sans se stabiliser pour theta = 0.50, alors "
        "ChebyshevErrorExponent(1/2) sous la forme |E| <= C x^(1/2) avec C CONSTANT "
        "est refutee par la mesure — ce qui est coherent avec le theoreme de "
        "Littlewood : psi(x) - x = Omega_pm(sqrt(x) log log log x)."
    ),
}


# ---------------------------------------------------------------------------
# S2 — le residu echelonne et le seuil d'integralite
#
#   en un ZERO   : (w-rho)(-zeta'/zeta)(w)  ->  -m(rho),  donc module -> m = 1
#   hors zero    : ->  0
# ---------------------------------------------------------------------------
def neg_logderiv(w):
    return -mp.zeta(w, derivative=1) / mp.zeta(w)


radii = [mp.mpf("1e-3"), mp.mpf("1e-4"), mp.mpf("1e-5"), mp.mpf("1e-6")]

at_zero = []
for k in [1, 2, 3]:
    rho = mp.zetazero(k)
    row = {"zero": str(mp.nstr(rho, 12))}
    for r in radii:
        w = rho + r  # approche radiale
        row[f"r={mp.nstr(r,1)}"] = float(abs((w - rho) * neg_logderiv(w)))
    at_zero.append(row)

# points strictement a droite de la ligne, loin du pole s=1 : aucun zero connu
right_pts = [mp.mpf("0.75") + 20j, mp.mpf("0.9") + 50j, mp.mpf("0.6") + 100j]
off_zero = []
for c in right_pts:
    row = {"point": str(mp.nstr(c, 10))}
    for r in radii:
        row[f"r={mp.nstr(r,1)}"] = float(abs(r * neg_logderiv(c + r)))
    off_zero.append(row)

OUT["S2_residue_threshold"] = {
    "en_un_vrai_zero": at_zero,
    "a_droite_sans_zero": off_zero,
    "note": (
        "En un zero le residu echelonne tend vers la multiplicite m = 1 : le seuil 1 "
        "est donc ATTEINT, et non depasse. Le budget est TENDU — il ne peut pas etre "
        "abaisse sous 1. A droite, sans zero, il tend vers 0 : le budget y est "
        "plausible avec une marge maximale."
    ),
}


# ---------------------------------------------------------------------------
# S1 — bande : les zeros non triviaux ont 0 < Re < 1  (controle de sanite)
# ---------------------------------------------------------------------------
res = [mp.re(mp.zetazero(k)) for k in range(1, 51)]
OUT["S1_strip"] = {
    "n_zeros": 50,
    "min_Re": float(min(res)),
    "max_Re": float(max(res)),
    "tous_dans_0_1": bool(all(0 < r < 1 for r in res)),
}


# ---------------------------------------------------------------------------
# S4 — P4 : positivite du canal combine, et ce qu'elle devient sans le pole
# ---------------------------------------------------------------------------
def chi3(n):
    r = n % 3
    return 0 if r == 0 else (1 if r == 1 else -1)


coeffs, coeffs_minus_pole = [], []
lam = {}
for q, lp in prime_powers:
    if q <= 20000:
        lam[q] = lp
for n in range(2, 20001):
    L = lam.get(n, 0.0)
    c = L * (1 + chi3(n))
    coeffs.append(c)
    coeffs_minus_pole.append(c - 1.0)

OUT["S4_combined_channel_positivity"] = {
    "n_termes": len(coeffs),
    "min_coeff_Lambda_x_(1+chi3)": round(min(coeffs), 6),
    "tous_positifs_ou_nuls": bool(min(coeffs) >= 0),
    "min_apres_retrait_du_pole": round(min(coeffs_minus_pole), 6),
    "signes_apres_retrait_du_pole": bool(min(coeffs_minus_pole) >= 0),
    "note": (
        "La positivite brute est CONFIRMEE. Mais apres retrait du pole 1/(s-1) les "
        "coefficients deviennent Lambda(n)(1+chi3(n)) - 1, qui prennent des valeurs "
        "NEGATIVES : le theoreme de Landau ne s'applique donc pas. L'avertissement "
        "du Tour 10DC est confirme par la mesure."
    ),
}

print(json.dumps(OUT, indent=2, default=str))
